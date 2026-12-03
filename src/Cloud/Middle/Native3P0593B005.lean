import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(338679132378361577,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (593,377,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,377,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)) .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (593,377,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,377,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,377,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (593,380,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,380,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,380,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (593,384,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,384,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (593,384,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (593,384,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (593,384,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (593,384,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,384,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (593,384,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (593,384,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,384,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,384,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (593,385,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,385,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,385,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (593,386,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,386,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,386,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(337794852659358022,338679132378361577),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (593,390,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,390,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(337794852659358022,338679132378361577),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,390,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(337794852659358022,338679132378361577),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(337794852659358022,338679132378361577),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,390,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(338679132378361577,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (593,391,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,391,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)) .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (593,391,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,391,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (593,391,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,391,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (593,391,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,391,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,391,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (593,392,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,392,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,7074237752028440),(4759469388399736,5439393586742556),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,392,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11LLL : native3View.lookup (593,400,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,400,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (593,400,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,400,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨38746604204559360,[6, 2, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨33310989833368576,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR11RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11RLL : native3View.lookup (593,400,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,400,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨38746604204559360,[6, 2, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨33310989833368576,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (593,400,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (593,409,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,409,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,409,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6119317785085375),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,409,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (593,415,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,415,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (593,415,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,415,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,415,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,415,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B005
