import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0577B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (577,772,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (577,772,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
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

theorem source_R00 : hybridView.lookup (577,772,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (577,772,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (577,772,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (577,772,6,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,6,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LRL : native3View.lookup (577,772,7,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,7,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (577,772,8,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,8,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (577,772,9,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,9,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (577,772,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (577,772,10,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,10,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (577,772,11,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,11,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (577,772,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,2) (.branch (2,0) .done .done) .done)))) .done) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (577,772,12,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,12,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (577,772,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (577,772,13,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,772,13,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨23462844319202304,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22638650654108672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12404368215854848,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7020346347236352,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156749576962816,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2374634924562944,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (577,772,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (577,773,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,773,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (577,773,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,773,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (577,773,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) (.branch (1,1) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨30367147293563904,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18710146882717696,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7894485893345280,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669965945763840,[6, 2, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6140520803584768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2275327218952448,[8, 5, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (577,773,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,773,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (577,773,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (577,776,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09RLL : native3View.lookup (577,776,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,776,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (577,776,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,776,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR09RRL : native3View.lookup (577,776,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,776,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (577,776,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,776,5,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (577,776,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (577,777,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (577,777,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (577,777,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (577,777,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR12RRL : native3View.lookup (577,777,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (577,777,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (577,777,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RLL : native3View.lookup (577,777,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (577,777,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (577,777,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (577,777,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (577,777,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR14RLL : native3View.lookup (577,777,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (577,777,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (577,777,10,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,10,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (577,777,11,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,11,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (577,777,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (577,777,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (577,777,13,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,13,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (577,777,14,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,14,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (577,777,15,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,15,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (577,777,16,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,16,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (577,777,17,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,17,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (577,777,18,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,18,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (577,777,19,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,777,19,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (577,777,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0577B036
