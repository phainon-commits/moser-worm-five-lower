import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨43348728873490944,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨25928481158358784,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2780384006078208,[3, 4, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,6807,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6807,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨43348728873490944,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨25928481158358784,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2780384006078208,[3, 4, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 5, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨43348728873490944,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨25928481158358784,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2780384006078208,[3, 4, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,6807,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(0,1768559438007110),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(0,1768559438007110),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨43348728873490944,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨25928481158358784,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2780384006078208,[3, 4, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,6807,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR02LLL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 6, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(0,1768559438007110),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨43348728873490944,[1, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨25928481158358784,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2780384006078208,[3, 4, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,6807,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨31279664700172032,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17229885546305024,[5, 6, 4, 7, 12, 0, 9, 8, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10491701130640640,[1, 6, 7, 12, 0, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8807806286453504,[1, 6, 7, 12, 0, 9, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4248536374356736,[1, 6, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨31279664700172032,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17229885546305024,[5, 6, 4, 7, 12, 0, 9, 8, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10491701130640640,[1, 6, 7, 12, 0, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8807806286453504,[1, 6, 7, 12, 0, 9, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4248536374356736,[1, 6, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR03RLR : native3View.lookup (382,6819,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6819,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨31279664700172032,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17229885546305024,[5, 6, 4, 7, 12, 0, 9, 8, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10491701130640640,[1, 6, 7, 12, 0, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8807806286453504,[1, 6, 7, 12, 0, 9, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4248536374356736,[1, 6, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,6819,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,6921,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,6924,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (382,6924,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6924,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (382,6924,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6924,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (382,6924,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6924,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (382,6924,3,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6924,3,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,6924,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨39447273741370880,[4, 0, 9, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32610320296557056,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,6983,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(148558992792597245,152096111668611465),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,9518938776799473),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,4716158501352293),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (382,7104,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7104,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,7104,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,9518938776799473),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(148558992792597245,152096111668611465),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨32393134341291264,[1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229390630895360,[6, 7, 0, 8, 10, 1]⟩,.terminal⟩,⟨⟨2314083184379648,[6, 7, 0, 9, 8, 1]⟩,.terminal⟩,⟨⟨23120985881361664,[7, 0, 9, 8, 1, 11, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,7104,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR10RRL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR10RRR : native3View.lookup (382,7108,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7108,0,0),boxR10RRR,exactR10RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,7108,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR11RL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR11RRL : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨21846463094622976,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8581557520042240,[1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404446162800896,[7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3821746134742272,[9, 8, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12670409138975232,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3215571732026880,[7, 0, 9, 8, 10, 1, 5, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127090696404736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1390309558312704,[8, 3, 5, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done)) .done) .done)) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (382,7108,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7108,1,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (382,7108,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12RL : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(0,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,7165,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13LL : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13LLL : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨32673432797230848,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨28694554756125440,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨6087034754433024,[0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2979022517129472,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨1141893008675328,[3, 1, 11, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨481656204333824,[0, 8, 1, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13LRL : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨32673432797230848,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨28694554756125440,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨6087034754433024,[0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2979022517129472,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨1141893008675328,[3, 1, 11, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨481656204333824,[0, 8, 1, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,7165,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7165,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,7165,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14RRR : native3View.lookup (382,7365,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7365,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,7365,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (382,7454,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (382,7454,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,7454,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (382,7454,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (382,7454,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (382,7454,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7454,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,7454,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B056
