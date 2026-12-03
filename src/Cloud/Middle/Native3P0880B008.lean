import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def boxR00LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,1693,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def boxR01LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

theorem exactR01LLR : native3View.lookup (880,1707,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1707,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def boxR01RLL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,1707,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def boxR02RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def boxR02RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨59421166667697408,[10, 11, 1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5640949475701760,[10, 3, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2016148927479296,[10, 11, 1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨4979328967049472,[10, 11, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 2 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

theorem exactR02RLR : native3View.lookup (880,1744,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1744,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def boxR02RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨59421166667697408,[10, 11, 1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨5640949475701760,[10, 3, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2016148927479296,[10, 11, 1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨4979328967049472,[10, 11, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 2 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,1768559438007110),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195)]

theorem exactR02RRR : native3View.lookup (880,1744,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1744,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,1744,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

theorem exactR03LRR : native3View.lookup (880,1773,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1773,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR03RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,1773,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR04LLR : native3View.lookup (880,1856,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1856,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR04LRR : native3View.lookup (880,1856,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1856,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,1856,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR05LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 11, 3, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,1931,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR06LLR : native3View.lookup (880,1933,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1933,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR06LRR : native3View.lookup (880,1933,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1933,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,1933,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,1989,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR08RLL : native3View.lookup (880,1989,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR08RLR : native3View.lookup (880,1989,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR08RRL : native3View.lookup (880,1989,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR08RRR : native3View.lookup (880,1989,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,1989,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,1989,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,1989,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (880,1989,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LLR : native3View.lookup (880,1989,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LRL : native3View.lookup (880,1989,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LRR : native3View.lookup (880,1989,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,1989,7,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,1989,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,1989,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,1989,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR14LLR : native3View.lookup (880,2000,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,2000,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

theorem exactR14LRR : native3View.lookup (880,2000,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,2000,1,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))) .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R14 : hybridView.lookup (880,2000,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

theorem exactR15LRR : native3View.lookup (880,2121,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,2121,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)) .done) .done))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (880,2121,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B008
