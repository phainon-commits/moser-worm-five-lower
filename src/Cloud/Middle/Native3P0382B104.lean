import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B104
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)))) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (382,12668,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12668,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,12668,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (382,12686,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12686,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR01LLR : native3View.lookup (382,12686,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12686,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (382,12686,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12686,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR01RLR : native3View.lookup (382,12686,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12686,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,12686,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR02RLL : native3View.lookup (382,12698,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12698,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR02RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,12698,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR03L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,12729,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,12735,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR05LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR05LLR : native3View.lookup (382,12755,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12755,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR05RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def boxR05RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR05RLL : native3View.lookup (382,12755,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12755,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR05RLR : native3View.lookup (382,12755,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12755,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,12755,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR06RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

theorem exactR06RLL : native3View.lookup (382,12817,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12817,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

theorem exactR06RLR : native3View.lookup (382,12817,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12817,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,12817,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR07L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR07LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR07RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR07RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,12822,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR08L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def boxR08RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,5381801554707742)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,12829,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,12866,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

theorem exactR10LRR : native3View.lookup (382,12963,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,12963,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,12963,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR11LRL : native3View.lookup (382,13026,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13026,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,13026,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (382,13026,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,13026,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,13026,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR13LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR13LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (382,13049,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR14LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6799241983428195),(5381801554707742,6458161865649291)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,13085,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def boxR15L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,13107,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B104
