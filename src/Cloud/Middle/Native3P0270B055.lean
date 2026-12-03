import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨20369540464068352,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5057753627636480,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4345762503699968,[6, 4, 7, 9, 0, 2, 5, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26686264518235648,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15598272924287488,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨20369540464068352,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5057753627636480,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4345762503699968,[6, 4, 7, 9, 0, 2, 5, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26686264518235648,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15598272924287488,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (270,8011,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8011,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨20369540464068352,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5057753627636480,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4345762503699968,[6, 4, 7, 9, 0, 2, 5, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26686264518235648,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15598272924287488,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (270,8011,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨20369540464068352,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5057753627636480,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4345762503699968,[6, 4, 7, 9, 0, 2, 5, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26686264518235648,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15598272924287488,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨20369540464068352,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5057753627636480,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4345762503699968,[6, 4, 7, 9, 0, 2, 5, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26686264518235648,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15598272924287488,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (270,8011,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8012,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8012,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)) .done) .done) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8012,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (270,8012,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8012,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,8012,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8012,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (270,8012,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (270,8012,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8012,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,8012,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8012,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (270,8012,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07RLL : native3View.lookup (270,8012,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8012,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8012,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨54046817920363008,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨781161513249536,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11323775909596160,[6, 4, 7, 0, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058624798972928,[11, 4, 7, 9, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨1187346313246464,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨3659867582499840,[11, 4, 7, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8012,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨29833084791186944,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19883393878564864,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨22341115368176128,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8016,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨29833084791186944,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19883393878564864,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨22341115368176128,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (270,8016,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8016,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,8016,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8016,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8016,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨29833084791186944,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19883393878564864,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨22341115368176128,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8016,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨29833084791186944,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19883393878564864,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨22341115368176128,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR12RLL : native3View.lookup (270,8016,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8016,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-16318180760227671,-14958332363542032),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8016,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done))) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8019,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (270,8019,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8019,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,8019,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8019,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8019,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨21856171456767232,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6207235428361728,[0, 2, 3, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨12357706387962880,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨25575790688667392,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5177561260311808,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨883128815856896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8019,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B055
