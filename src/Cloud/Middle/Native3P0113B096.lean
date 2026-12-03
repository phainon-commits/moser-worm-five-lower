import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B096
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨19179359540483328,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4490224018625280,[8, 5, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16562314178995200,[7, 12, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18824527102176000,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13001169197648128,[12, 0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,2813,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR01LLL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-12916323731298583,-11839963420357035),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (113,2814,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2814,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (113,2814,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2814,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,2814,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨23288802005409280,[10, 1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22882278701563392,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12680524429500416,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10777558181991168,[4, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2428430719463680,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨23288802005409280,[10, 1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22882278701563392,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12680524429500416,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10777558181991168,[4, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2428430719463680,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,2814,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨23288802005409280,[10, 1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22882278701563392,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12680524429500416,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10777558181991168,[4, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2428430719463680,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (113,2814,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2814,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨23288802005409280,[10, 1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22882278701563392,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12680524429500416,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10777558181991168,[4, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2428430719463680,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,3) .done .done)))

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (113,2814,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2814,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨23288802005409280,[10, 1, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨22882278701563392,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12680524429500416,[10, 1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10777558181991168,[4, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2428430719463680,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,2814,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨51045455639614720,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨21012138398313216,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done) .done))))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,2818,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨51045455639614720,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨21012138398313216,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (113,2818,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2818,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (113,2818,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2818,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (113,2818,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2818,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (113,2818,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2818,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,2818,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06LLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (113,2819,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2819,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (113,2819,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2819,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (113,2819,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2819,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (113,2819,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2819,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (113,2819,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2819,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,2819,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,2822,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (113,2822,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (113,2822,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (113,2822,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,2822,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (113,2822,7,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,7,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (113,2822,8,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,8,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (113,2822,9,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,9,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR08RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (113,2822,10,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,10,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (113,2822,11,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,11,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,2822,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def boxR09RRL : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (113,2822,12,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2822,12,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,2822,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨9626147056252672,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨48182564237283328,[10, 1, 11, 4, 0, 2]⟩,.terminal⟩,⟨⟨1569695071004672,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨12679187673387264,[0, 2, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR10RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (113,2823,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2823,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3739583090885507,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (113,2823,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2823,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,2823,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨21192869072067072,[10, 1, 7, 12, 0, 8, 5]⟩,.terminal⟩,⟨⟨19645134988403200,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15392011730201088,[2, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨13753964611540480,[10, 1, 3, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2073613635716096,[10, 1, 3, 7, 12, 0, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (113,2825,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2825,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨21192869072067072,[10, 1, 7, 12, 0, 8, 5]⟩,.terminal⟩,⟨⟨19645134988403200,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15392011730201088,[2, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨13753964611540480,[10, 1, 3, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2073613635716096,[10, 1, 3, 7, 12, 0, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (113,2825,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2825,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨21192869072067072,[10, 1, 7, 12, 0, 8, 5]⟩,.terminal⟩,⟨⟨19645134988403200,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15392011730201088,[2, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨13753964611540480,[10, 1, 3, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2073613635716096,[10, 1, 3, 7, 12, 0, 8, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,2825,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (113,2830,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2830,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (113,2830,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2830,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,2830,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (113,2830,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2830,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (113,2830,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2830,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨67785972263910400,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨4271621774017536,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,2830,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (113,2846,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2846,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,2846,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (113,2846,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2846,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (113,2846,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2846,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨18485488526471680,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨53572105511456256,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (113,2846,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2846,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,2846,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B096
