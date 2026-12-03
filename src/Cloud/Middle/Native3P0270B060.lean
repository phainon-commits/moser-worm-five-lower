import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (270,8112,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (270,8112,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,5,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,8112,6,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,6,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (270,8112,7,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,7,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (270,8112,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (270,8112,8,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,8,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,8112,9,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,9,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (270,8112,10,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,10,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (270,8112,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (270,8112,11,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,11,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (270,8112,12,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,12,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8112,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR03LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR03LRL : native3View.lookup (270,8112,13,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,13,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLR : native3View.lookup (270,8112,14,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,14,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR03RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR03RRL : native3View.lookup (270,8112,15,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,15,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8112,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8112,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05LLL : native3View.lookup (270,8112,16,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,16,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05LLR : native3View.lookup (270,8112,17,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,17,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR05RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR05RLL : native3View.lookup (270,8112,18,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8112,18,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (270,8112,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (270,8112,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8120,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8120,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8120,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8120,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (270,8121,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,8121,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,8121,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8121,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (270,8121,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (270,8121,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,8121,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8121,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8121,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14RLL : native3View.lookup (270,8121,6,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8121,6,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8121,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done))))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (270,8122,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8122,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,8122,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8122,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8122,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B060
