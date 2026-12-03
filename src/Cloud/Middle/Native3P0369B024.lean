import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (369,724,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,724,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (369,724,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,724,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨16427334326905344,[0, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22351650845818624,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨8896542570884352,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨22512365528319488,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1869700766000128,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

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

def boxR00R : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,724,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (369,724,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,724,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (369,724,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,724,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨16427334326905344,[0, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22351650845818624,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨8896542570884352,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨22512365528319488,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1869700766000128,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,724,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨16427334326905344,[0, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22351650845818624,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨8896542570884352,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨22512365528319488,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1869700766000128,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (369,724,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,724,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨16427334326905344,[0, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22351650845818624,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨8896542570884352,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨22512365528319488,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1869700766000128,[12, 0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,724,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (369,725,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,725,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (369,725,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,725,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,725,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (369,725,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,725,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,6799241983428195),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,725,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (369,725,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,725,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,725,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (369,727,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,727,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,727,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (369,727,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,727,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,727,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (369,727,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,727,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨10543332950446336,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨11960388136493568,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378252434075392,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨34936543118547712,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4239077398364928,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,727,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨41782757795403520,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23893909533974784,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4737828847600384,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1643097860949248,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (369,729,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,729,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨41782757795403520,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23893909533974784,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4737828847600384,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1643097860949248,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (369,729,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,729,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,729,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨41782757795403520,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23893909533974784,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4737828847600384,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1643097860949248,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (369,729,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,729,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(60131020892241743,61310060517579817),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,729,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨38700028181309696,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨33357565856618240,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,736,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 12]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (369,740,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LRR : native3View.lookup (369,740,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨26039037757631744,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16642626961156096,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10301744963389696,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19074184355750400,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,740,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (369,740,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (369,740,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (369,740,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (369,740,5,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,740,5,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨26039037757631744,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16642626961156096,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10301744963389696,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19074184355750400,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,740,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR14RLL : native3View.lookup (369,744,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,744,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨25762134384133120,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16796044100457472,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10363096223520768,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19136319329816576,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (369,744,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR15LLL : native3View.lookup (369,744,5,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,744,5,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨25762134384133120,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16796044100457472,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10363096223520768,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19136319329816576,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR15LRL : native3View.lookup (369,744,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,744,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨25762134384133120,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16796044100457472,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10363096223520768,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19136319329816576,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR15RRL : native3View.lookup (369,744,7,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,744,7,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,62489100142917890),(209132153544340764,209574293403842542),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨25762134384133120,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨16796044100457472,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10363096223520768,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19136319329816576,[10, 11, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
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

theorem source_R15 : hybridView.lookup (369,744,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B024
