import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨33870196541394944,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8364965794450688,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7166548770238464,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1728474187907840,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12604378836661248,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨642541385657088,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7680488521617664,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨33870196541394944,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8364965794450688,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7166548770238464,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1728474187907840,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12604378836661248,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨642541385657088,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨7680488521617664,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)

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

theorem source_R00 : hybridView.lookup (593,631,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (593,634,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (593,634,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (593,634,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (593,634,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,634,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (593,634,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (593,634,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (593,634,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,634,6,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,634,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(10611356628042660,14148475504056880),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,634,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (593,635,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (593,635,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (593,635,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (593,635,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (593,635,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,4,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,635,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RLL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (593,635,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (593,635,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (593,635,7,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,635,7,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,635,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,635,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(10611356628042660,14148475504056880),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,635,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (593,636,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,636,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (593,636,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,636,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (593,636,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,636,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,636,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,636,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,636,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨24281402123304960,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6281509722714880,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15089155348346368,[7, 1, 3, 8, 5, 4, 0, 6, 2]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨8069824048069376,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14678376782052608,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3657326013439744,[6, 2, 7, 10, 1, 3, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,637,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨35286423420967424,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16417915168742144,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10474300543652352,[0, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨9878954904566016,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨35286423420967424,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16417915168742144,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10474300543652352,[0, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨9878954904566016,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,642,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨35286423420967424,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16417915168742144,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10474300543652352,[0, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨9878954904566016,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨35286423420967424,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16417915168742144,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10474300543652352,[0, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨9878954904566016,[6, 2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,642,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨27087248542391808,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12056061868675072,[7, 1, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19127389017784832,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9566518833904128,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4220375775172096,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,645,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (593,646,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,646,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,646,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B013
