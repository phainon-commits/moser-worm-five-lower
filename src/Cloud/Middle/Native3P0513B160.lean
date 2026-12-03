import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B160
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (513,8636,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,8636,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01L : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (513,8636,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (513,8636,8,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,8,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,8636,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02L : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (513,8636,9,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,9,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (513,8636,10,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,10,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,8636,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (513,8637,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (513,8637,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (513,8637,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (513,8637,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,8637,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04L : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (513,8637,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LRL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (513,8637,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,5,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04RLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (513,8637,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04RRL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (513,8637,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,7,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,8637,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR05LRR : native3View.lookup (513,8637,8,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8637,8,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,8637,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def boxR06RRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

theorem exactR06RRR : native3View.lookup (513,8638,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8638,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,8638,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07L : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR07RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8638,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08L : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR08RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR08RLL : native3View.lookup (513,8638,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8638,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR08RLR : native3View.lookup (513,8638,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8638,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,8638,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def boxR09LRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8639,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR10RL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR10RLL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR10RLL : native3View.lookup (513,8639,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8639,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR10RLR : native3View.lookup (513,8639,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8639,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,8639,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR11RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR11RLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR11RLL : native3View.lookup (513,8640,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8640,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR11RLR : native3View.lookup (513,8640,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8640,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,8640,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8641,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13L : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR13RRL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR13RRL : native3View.lookup (513,8641,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8641,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8641,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14L : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14RL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR14RRL : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR14RRL : native3View.lookup (513,8641,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8641,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8641,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63078619955586927,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LLL : native3View.lookup (513,8642,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LLR : native3View.lookup (513,8642,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15LRL : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LRL : native3View.lookup (513,8642,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (513,8642,5,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8642,5,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8642,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B160
