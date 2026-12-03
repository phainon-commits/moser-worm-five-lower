import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (625,1738,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,1738,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,1738,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(62489100142917890,63668139768255964),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨42973705388425472,[5, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19660554499800320,[7, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6916452510614272,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2506881639087872,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) .done .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,1738,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (625,1740,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (625,1740,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,1,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,1740,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨29636522668681984,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨24650053638597120,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨10952466863425280,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨4826827873384192,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1991722993839360,[7, 1, 3, 5, 12, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (625,1740,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,1740,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (625,1740,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (625,1740,4,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,4,0),boxR06RRR,exactR06RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,1740,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨29636522668681984,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨24650053638597120,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨10952466863425280,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨4826827873384192,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1991722993839360,[7, 1, 3, 5, 12, 0]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (625,1740,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (625,1740,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1740,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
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

theorem source_R07 : hybridView.lookup (625,1740,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨29636522668681984,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨24650053638597120,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨10952466863425280,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨4826827873384192,[7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1991722993839360,[7, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,1740,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (625,1742,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1742,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨18938077556209664,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨15744533338744320,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨37374983142973952,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (625,1742,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1742,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨18938077556209664,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨15744533338744320,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨37374983142973952,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (625,1742,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,1742,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (625,1742,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1742,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨18938077556209664,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨15744533338744320,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨37374983142973952,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,1742,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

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

def boxR12R : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,1745,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,1745,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,1745,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨32535320488432896,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1292684257427968,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1797096561928704,[10, 1, 3, 5, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21984010850758656,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11396024425200384,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3052457454179328,[3, 5, 12, 0, 9, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(310382181370247816,311266461089251372),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (625,1745,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B018
