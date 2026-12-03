import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (270,7653,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7653,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,7653,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (270,7653,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7653,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (270,7653,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7653,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,7653,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR02RLL : native3View.lookup (270,7653,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7653,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR02RRL : native3View.lookup (270,7653,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7653,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨52619154384581376,[5, 1, 6, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19438439653346560,[1, 4, 7, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,7653,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (270,7677,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7677,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (270,7677,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7677,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,1) (.branch (2,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done) .done))) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,7677,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR04LRL : native3View.lookup (270,7677,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7677,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR04RRL : native3View.lookup (270,7677,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7677,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,7677,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨42047502481598208,[2, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨20334766297604352,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9675325258725376,[2, 5, 1, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (270,7683,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,7683,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (270,7683,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,7683,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,7683,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨42047502481598208,[2, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨20334766297604352,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9675325258725376,[2, 5, 1, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (270,7683,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,7683,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (270,7683,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7683,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,7683,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (270,7687,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (270,7687,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,7687,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,7687,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (1,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (270,7687,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,7687,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,7687,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,7687,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,7687,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (270,7687,7,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,7,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (270,7687,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,7687,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (270,7687,9,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,9,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (270,7687,10,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,10,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (270,7687,11,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,11,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,7687,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-14958332363542032),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨155703511095808,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨34881179910683392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10570561865777920,[4, 7, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26450148750370816,[7, 0, 2, 5, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR11LLR : native3View.lookup (270,7687,12,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,12,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,7687,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (270,7687,13,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,13,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-1359848396685640,0),(4305441243766194,6458161865649291)]

theorem exactR12LLR : native3View.lookup (270,7687,14,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7687,14,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,7687,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (270,7688,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7688,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (270,7688,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7688,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,7688,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7688,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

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

theorem source_R13 : hybridView.lookup (270,7688,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,7688,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (270,7688,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7688,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (270,7688,4,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7688,4,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (270,7688,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B025
