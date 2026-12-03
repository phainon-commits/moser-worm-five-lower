import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 5]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,1681,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,3537118876014220),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (593,1694,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1694,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,1694,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,1694,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨56756644156936960,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10467939253735680,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4833010627255296,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,3537118876014220),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (593,1703,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1703,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,1703,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨56756644156936960,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10467939253735680,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4833010627255296,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,1703,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(330720614907329582,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(330720614907329582,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨56756644156936960,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10467939253735680,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4833010627255296,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (593,1703,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1703,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,1703,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(0,3537118876014220),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (593,1706,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1706,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,3537118876014220),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (593,1706,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1706,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,1706,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,1706,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,1706,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (593,1713,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1713,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,1713,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,66026219018932111),(328952055469322472,330720614907329582),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,1713,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(0,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(0,3537118876014220),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR11RLL : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (593,1720,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1720,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (593,1720,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1720,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (593,1720,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (593,1721,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1721,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LRL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (593,1721,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1721,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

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

def boxR12R : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,1721,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (593,1722,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1722,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (593,1722,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1722,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-339962099171410,0),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,1722,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (593,1726,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1726,0,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (593,1726,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (593,1737,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1737,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (593,1737,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1737,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,1737,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B059
