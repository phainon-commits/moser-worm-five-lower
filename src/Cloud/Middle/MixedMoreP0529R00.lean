import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0529R00
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]

def boxWholeL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]

def boxWholeLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,339962099171409),(-1345450388676937,-1076360310941549)]

def boxWholeLLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3094979016512442),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,339962099171409),(-1345450388676937,-1076360310941549)]

def ruleWholeLLL : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLLL : EfficientHigh.check ruleWholeLLL boxWholeLLL = true := by decide +kernel

theorem areaWholeLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLL boxWholeLLL).symm.trans geometryWholeLLL) hit

def boxWholeLLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,339962099171409),(-1345450388676937,-1076360310941549)]

def boxWholeLLRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,339962099171409),(-1345450388676937,-1076360310941549)]

def ruleWholeLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLRL : EfficientHigh.check ruleWholeLLRL boxWholeLLRL = true := by decide +kernel

theorem areaWholeLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRL boxWholeLLRL).symm.trans geometryWholeLLRL) hit

def boxWholeLLRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,339962099171409),(-1345450388676937,-1076360310941549)]

def boxWholeLLRRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,339962099171409),(-1345450388676937,-1210905349809243)]

def ruleWholeLLRRL : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLLRRL : EfficientHigh.check ruleWholeLLRRL boxWholeLLRRL = true := by decide +kernel

theorem areaWholeLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRL boxWholeLLRRL).symm.trans geometryWholeLLRRL) hit

def boxWholeLLRRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,339962099171409),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,339962099171409),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRLLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRLLLL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3094979016512442,3316048946263331),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLLLL : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLLRRRLLLL : EfficientHigh.check ruleWholeLLRRRLLLL boxWholeLLRRRLLLL = true := by decide +kernel

theorem areaWholeLLRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLLLL boxWholeLLRRRLLLL).symm.trans geometryWholeLLRRRLLLL) hit

def boxWholeLLRRRLLLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3316048946263331,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRLLLRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3316048946263331,3537118876014220),(-2719696793371279,-2039772595028460),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLLLRL : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryWholeLLRRRLLLRL : EfficientHigh.check ruleWholeLLRRRLLLRL boxWholeLLRRRLLLRL = true := by decide +kernel

theorem areaWholeLLRRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLLLRL boxWholeLLRRRLLLRL).symm.trans geometryWholeLLRRRLLLRL) hit

def boxWholeLLRRRLLLRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3316048946263331,3537118876014220),(-2039772595028460,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def boxWholeLLRRRLLLRRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3316048946263331,3537118876014220),(-2039772595028460,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-3399620991714099),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLLLRRL : FullHigh.Rule := .corner [⟨⟨22247871761242368,[2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨42808687041265664,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨7001035235419904,[2, 10, 1, 5, 12, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryWholeLLRRRLLLRRL : EfficientHigh.check ruleWholeLLRRRLLLRRL boxWholeLLRRRLLLRRL = true := by decide +kernel

theorem areaWholeLLRRRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLLLRRL boxWholeLLRRRLLLRRL).symm.trans geometryWholeLLRRRLLLRRL) hit

def boxWholeLLRRRLLLRRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3316048946263331,3537118876014220),(-2039772595028460,-1359848396685640),(-4305441243766195,-4170896204898502),(-3399620991714099,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryWholeLLRRRLLLRRR : EfficientHigh.check ruleWholeLLRRRLLLRRR boxWholeLLRRRLLLRRR = true := by decide +kernel

theorem areaWholeLLRRRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLLLRRR boxWholeLLRRRLLLRRR).symm.trans geometryWholeLLRRRLLLRRR) hit

theorem areaWholeLLRRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRRLLLRR 5 hit with left | right
  · exact areaWholeLLRRRLLLRRL p w left
  · exact areaWholeLLRRRLLLRRR p w right

theorem areaWholeLLRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRRLLLR 3 hit with left | right
  · exact areaWholeLLRRRLLLRL p w left
  · exact areaWholeLLRRRLLLRR p w right

theorem areaWholeLLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRRLLL 2 hit with left | right
  · exact areaWholeLLRRRLLLL p w left
  · exact areaWholeLLRRRLLLR p w right

def boxWholeLLRRRLLR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,169981049585704),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLLR : FullHigh.Rule := .corner [⟨⟨37861603688462336,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨34195990349465600,[8, 5, 12, 0, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryWholeLLRRRLLR : EfficientHigh.check ruleWholeLLRRRLLR boxWholeLLRRRLLR = true := by decide +kernel

theorem areaWholeLLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLLR boxWholeLLRRRLLR).symm.trans geometryWholeLLRRRLLR) hit

theorem areaWholeLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRRLL 1 hit with left | right
  · exact areaWholeLLRRRLLL p w left
  · exact areaWholeLLRRRLLR p w right

def boxWholeLLRRRLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4170896204898502),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(169981049585704,339962099171409),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRLR : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLLRRRLR : EfficientHigh.check ruleWholeLLRRRLR boxWholeLLRRRLR = true := by decide +kernel

theorem areaWholeLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRLR boxWholeLLRRRLR).symm.trans geometryWholeLLRRRLR) hit

theorem areaWholeLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRRL 7 hit with left | right
  · exact areaWholeLLRRRLL p w left
  · exact areaWholeLLRRRLR p w right

def boxWholeLLRRRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3094979016512442,3537118876014220),(-2719696793371279,-1359848396685640),(-4170896204898502,-4036351166030808),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,339962099171409),(-1210905349809243,-1076360310941549)]

def ruleWholeLLRRRR : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLLRRRR : EfficientHigh.check ruleWholeLLRRRR boxWholeLLRRRR = true := by decide +kernel

theorem areaWholeLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRRRR boxWholeLLRRRR).symm.trans geometryWholeLLRRRR) hit

theorem areaWholeLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRRR 4 hit with left | right
  · exact areaWholeLLRRRL p w left
  · exact areaWholeLLRRRR p w right

theorem areaWholeLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLRR 8 hit with left | right
  · exact areaWholeLLRRL p w left
  · exact areaWholeLLRRR p w right

theorem areaWholeLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLR 6 hit with left | right
  · exact areaWholeLLRL p w left
  · exact areaWholeLLRR p w right

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLL 2 hit with left | right
  · exact areaWholeLLL p w left
  · exact areaWholeLLR p w right

def boxWholeLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(339962099171409,679924198342819),(-1345450388676937,-1076360310941549)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 7 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4036351166030808,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 4 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (529,560,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0529R00
