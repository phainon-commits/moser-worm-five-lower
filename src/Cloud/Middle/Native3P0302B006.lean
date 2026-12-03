import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (302,426,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (302,426,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (302,426,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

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

def boxR00R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (302,426,5,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,5,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (302,426,6,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,6,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (302,426,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (302,426,8,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,426,8,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (302,426,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (302,430,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (302,430,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (302,430,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (302,430,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (302,430,4,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,4,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (302,430,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,5,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,430,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(21222713256085320,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 0, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,430,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (302,430,6,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,6,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (302,430,7,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,430,7,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(21222713256085320,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,430,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (302,432,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (302,432,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,1,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (302,432,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (302,432,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (302,432,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,4,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (302,432,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(21222713256085320,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 0, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,432,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (302,432,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (302,432,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (302,432,7,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,432,7,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(21222713256085320,28296951008113761),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,432,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (302,433,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,433,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (302,433,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,433,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (302,433,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,433,2,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (302,433,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (302,440,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,440,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (302,440,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,440,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (302,440,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,440,2,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (302,440,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (302,440,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,440,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (302,440,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,440,4,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (302,440,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (302,442,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,442,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (302,442,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,442,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (302,442,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,442,2,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (302,442,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨16629740079296768,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32067138876161024,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨21570040114512896,[6, 4, 7, 0, 9, 2, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1790674967957248,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (302,452,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨38539705358802176,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨20827386805943808,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12690501873181952,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (302,459,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,459,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (302,459,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,459,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (302,459,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,459,2,0),boxR12RRR,exactR12RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,459,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨38539705358802176,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨20827386805943808,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12690501873181952,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (302,459,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,459,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (302,459,5,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,459,5,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,459,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨52970054465889024,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨19087539572038912,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RLL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (302,462,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,462,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14RRL : native3View.lookup (302,462,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,462,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14RRR : native3View.lookup (302,462,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,462,2,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,462,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨52970054465889024,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨19087539572038912,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (302,462,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,462,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (302,462,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,462,4,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(-2719696793371279,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,462,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B006
