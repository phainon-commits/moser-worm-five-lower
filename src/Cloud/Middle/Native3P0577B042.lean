import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0577B042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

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

def boxR00R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (577,854,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,854,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,339962099171409),(-2959990855089260,-2690900777353873),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (577,854,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01LRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01LRR : native3View.lookup (577,855,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,0,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (577,855,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (577,855,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (577,855,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (577,855,3,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,3,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02LRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LRR : native3View.lookup (577,855,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,4,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (577,855,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (577,855,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,6,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (577,855,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (577,855,7,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,7,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (577,855,8,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,8,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (577,855,9,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,9,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (577,855,10,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,10,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (577,855,11,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,11,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (577,855,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (577,855,12,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,12,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (577,855,13,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,13,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (577,855,14,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,14,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (577,855,15,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,15,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (577,855,16,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,16,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (577,855,17,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,17,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (577,855,18,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,18,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (577,855,19,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,855,19,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (577,855,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (577,857,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,857,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05LLR : native3View.lookup (577,857,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,857,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨44446212397328384,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨27611381640599552,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (577,857,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,857,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨44446212397328384,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨27611381640599552,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (577,857,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (577,858,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (577,858,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (577,858,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (577,858,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (577,858,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (577,858,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (577,858,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (577,858,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (577,858,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (577,858,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,858,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (577,858,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (577,859,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (577,859,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (577,859,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (577,859,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (577,859,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (577,859,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (577,859,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (577,859,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (577,859,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (577,859,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (577,859,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (577,859,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (577,859,9,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,9,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (577,859,10,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,10,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (577,859,11,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,859,11,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (577,859,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LLL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (577,861,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (577,861,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (577,861,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (577,861,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (577,861,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (577,861,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RRR : native3View.lookup (577,861,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,861,6,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (577,861,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RLL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (577,862,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (577,862,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (577,862,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (577,862,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RLL : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (577,862,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,64847179393594037),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (577,862,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(0,3537118876014220),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (577,862,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (577,862,6,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,862,6,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (577,862,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0577B042
