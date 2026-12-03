import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B070
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR00L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨4717945038725888,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18598615167537408,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6084997497536512,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18459769586986496,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨13729336201331968,[12, 0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10466930545809664,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR00RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨4717945038725888,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18598615167537408,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6084997497536512,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18459769586986496,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨13729336201331968,[12, 0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10466930545809664,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,2066,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR01RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR01RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR01RRL : native3View.lookup (593,2070,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2070,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (593,2070,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR02LLL : native3View.lookup (593,2070,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2070,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02LRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR02LRL : native3View.lookup (593,2070,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2070,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR02RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR02RRL : native3View.lookup (593,2070,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2070,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,2070,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR03LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR03LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR03RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR03RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨4912496152290560,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨10439999245360384,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9517539792209920,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27941597277176576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19245961570890496,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (593,2070,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR04LL : Box := [(61310060517579817,62489100142917890),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,62489100142917890),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR04RL : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (593,2073,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR05RLL : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR05RLR : native3View.lookup (593,2073,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,2073,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR06LRR : native3View.lookup (593,2073,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,1,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,2073,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR07LLR : native3View.lookup (593,2073,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR07LRR : native3View.lookup (593,2073,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR07RLR : native3View.lookup (593,2073,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR07RRR : native3View.lookup (593,2073,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2073,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (593,2073,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR08LL : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨41508591368408576,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9287225393972480,[11, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7382490215802880,[0, 2, 7, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨7156643855746048,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6722643203997952,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,2074,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨41508591368408576,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9287225393972480,[11, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7382490215802880,[0, 2, 7, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨7156643855746048,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6722643203997952,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,2074,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨41508591368408576,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9287225393972480,[11, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7382490215802880,[0, 2, 7, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨7156643855746048,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6722643203997952,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,2074,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨41508591368408576,[2, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9287225393972480,[11, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7382490215802880,[0, 2, 7, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨7156643855746048,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6722643203997952,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR11RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR11RLR : native3View.lookup (593,2074,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2074,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1076360310941549,-538180155470775)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,-538180155470775)]

theorem exactR11RRR : native3View.lookup (593,2074,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2074,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,2074,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,2075,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,2075,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

theorem exactR14LLR : native3View.lookup (593,2075,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2075,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

theorem exactR14LRR : native3View.lookup (593,2075,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2075,1,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

theorem exactR14RLR : native3View.lookup (593,2075,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2075,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-538180155470775,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]

theorem exactR14RRR : native3View.lookup (593,2075,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2075,3,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (593,2075,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨14190229001097216,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨957321003757312,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨17933125421715200,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨21584593467667200,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨17392325143691008,[2, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨14190229001097216,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨957321003757312,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨17933125421715200,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨21584593467667200,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨17392325143691008,[2, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨14190229001097216,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨957321003757312,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨17933125421715200,[0, 2, 10, 1, 11, 3, 5]⟩,.terminal⟩,⟨⟨21584593467667200,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨17392325143691008,[2, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) (.branch (2,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(0,679924198342819),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,2077,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B070
