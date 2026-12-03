import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨1299173767309312,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨69380390473477120,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1378029797141504,[2, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨1299173767309312,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨69380390473477120,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1378029797141504,[2, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (609,1290,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1290,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨1299173767309312,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨69380390473477120,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1378029797141504,[2, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,1290,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨2067745908188672,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨64438469573466112,[1, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5551378556273152,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (609,1294,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨7322336377654528,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29424830820922368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨6030455435597312,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8358144705502720,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2741194993059840,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11160091552428032,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7020540152763136,[1, 3, 5, 12, 0, 9, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨7322336377654528,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29424830820922368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨6030455435597312,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8358144705502720,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2741194993059840,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11160091552428032,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7020540152763136,[1, 3, 5, 12, 0, 9, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (609,1297,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1297,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨7322336377654528,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29424830820922368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨6030455435597312,[7, 1, 3, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8358144705502720,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2741194993059840,[5, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11160091552428032,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7020540152763136,[1, 3, 5, 12, 0, 9, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (609,1297,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (609,1297,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (609,1301,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1301,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (609,1301,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1301,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,1301,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨34780265435859712,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20397923489571584,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨13668390587376640,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3211014525120000,[3, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨34780265435859712,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20397923489571584,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨13668390587376640,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3211014525120000,[3, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (609,1302,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1302,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨34780265435859712,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20397923489571584,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨13668390587376640,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3211014525120000,[3, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (609,1302,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨2066668936615680,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33964333025077248,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨30410046182488576,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5616545893746432,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨2066668936615680,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨33964333025077248,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨30410046182488576,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨5616545893746432,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (609,1304,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨59991961382554368,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6503951842057472,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5561680813316096,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (609,1313,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1313,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (609,1313,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1313,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07RRL : native3View.lookup (609,1313,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1313,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (609,1313,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR08RRR : native3View.lookup (609,1322,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1322,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (609,1322,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨684112570162944,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29091818086198016,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨26669383602282240,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15612279779284736,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (609,1330,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1330,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨684112570162944,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29091818086198016,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨26669383602282240,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15612279779284736,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (609,1330,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1330,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨684112570162944,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29091818086198016,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨26669383602282240,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15612279779284736,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (609,1330,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (609,1334,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1334,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (609,1334,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1334,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (609,1334,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1334,2,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,1334,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (609,1337,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1337,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 12]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (609,1337,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1337,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (609,1337,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1337,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,1337,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (609,1338,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (609,1338,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1338,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (609,1338,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(338679132378361577,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(338679132378361577,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (609,1339,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨40038165287851776,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21069255354212096,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2287608589044224,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7392955273577728,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1269609533242112,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (609,1347,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B012
