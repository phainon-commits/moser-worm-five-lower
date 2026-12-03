import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,683,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (593,683,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,683,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (593,683,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,683,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,683,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨33108763148312832,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26570853587008000,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8384551431538944,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3993425871068160,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,686,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨30922795528395264,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8061919623249152,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2454564161938944,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18932511364621824,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11685803359722752,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,689,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨33661221767876864,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38396372270051072,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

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

def boxR04R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨33661221767876864,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38396372270051072,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,690,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨33661221767876864,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38396372270051072,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (593,690,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,690,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (593,690,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,690,1,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (593,690,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨33661221767876864,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38396372270051072,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,690,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,3537118876014220),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,691,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,3537118876014220),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (593,691,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,691,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR08RLR : native3View.lookup (593,691,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,691,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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

theorem source_R08 : hybridView.lookup (593,691,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,3537118876014220),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,691,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(0,3537118876014220),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR10RLL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (593,692,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,692,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (593,692,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,692,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(66026219018932111,67205258644270184),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R10 : hybridView.lookup (593,692,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-2719696793371279,-2039772595028460),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨35119919357520640,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13365284404506112,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨23572390275901184,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,694,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨13245669985151744,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8775962395667456,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨50035961657108736,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (593,697,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,697,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨13245669985151744,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8775962395667456,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨50035961657108736,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,697,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (593,702,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,702,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨28797750316830720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1870373318682112,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31930452446113536,[1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3883139186313984,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5575878769987584,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (593,702,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,702,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨28797750316830720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1870373318682112,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31930452446113536,[1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3883139186313984,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5575878769987584,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (593,702,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (593,704,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,704,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (593,704,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,704,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (593,704,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,704,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (593,704,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,704,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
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

theorem source_R14 : hybridView.lookup (593,704,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,704,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B016
