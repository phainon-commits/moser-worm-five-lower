import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B074
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (593,2147,11,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,11,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (593,2147,12,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,12,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (593,2147,13,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,13,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (593,2147,14,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,14,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (593,2147,15,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,15,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (593,2147,16,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,16,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (593,2147,17,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,17,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,2147,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (593,2151,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (593,2151,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,2151,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done .done)))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (593,2151,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (593,2151,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

theorem exactR02LRR : native3View.lookup (593,2151,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,4,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (593,2151,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (593,2151,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (593,2151,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2151,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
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

theorem source_R02 : hybridView.lookup (593,2151,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR03LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,2152,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (593,2152,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2152,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,2152,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (593,2152,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2152,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (593,2152,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2152,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (593,2152,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2152,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RRL : native3View.lookup (593,2152,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2152,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨27837873894995712,[0, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30795874836759552,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨5655219656924416,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨7768625649248256,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,2152,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (593,2162,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,2162,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR07LLR : native3View.lookup (593,2162,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,2162,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 2, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,2162,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,2162,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (593,2162,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,2162,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR11LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (593,2162,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (593,2162,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-4305441243766195,0)]

theorem exactR11RRR : native3View.lookup (593,2162,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2162,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,2162,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done) .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨26042557739586048,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14232436904518656,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4884302111871488,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨26898297281951744,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

theorem exactR12LRL : native3View.lookup (593,2177,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2177,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨26042557739586048,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14232436904518656,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4884302111871488,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨26898297281951744,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 0 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

theorem exactR12RRL : native3View.lookup (593,2177,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2177,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨26042557739586048,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14232436904518656,[5, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4884302111871488,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨26898297281951744,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,2177,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨18416346864409088,[0, 2, 7, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17874365346066944,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13001166950838272,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11497391348700928,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11268323527912704,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done)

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

def boxR13R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13RLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR13RLL : native3View.lookup (593,2178,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2178,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨18416346864409088,[0, 2, 7, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17874365346066944,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13001166950838272,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11497391348700928,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11268323527912704,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR13RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR13RRL : native3View.lookup (593,2178,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2178,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨18416346864409088,[0, 2, 7, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17874365346066944,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13001166950838272,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11497391348700928,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11268323527912704,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,2178,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR14RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨18416346864409088,[0, 2, 7, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17874365346066944,[6, 2, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13001166950838272,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11497391348700928,[12, 0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11268323527912704,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR14RRR : native3View.lookup (593,2178,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2178,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (593,2178,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR15RLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR15RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR15RRL : native3View.lookup (593,2179,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2179,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR15RRR : native3View.lookup (593,2179,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2179,1,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,2179,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B074
