import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0284B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (284,288,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (284,288,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (284,288,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LRR : native3View.lookup (284,288,4,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,4,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (284,288,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (284,288,6,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,6,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (284,288,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (284,288,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (284,288,7,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,7,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (284,288,8,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,8,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (284,288,9,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,9,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (284,288,10,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,10,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (284,288,11,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,288,11,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (284,288,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 8 true (.side 5 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03LRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (284,347,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03RLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (284,347,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (284,347,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03RRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (284,347,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (284,347,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (284,347,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RRL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (284,347,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(284,347,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (284,347,1,0) = some boxR04 := by native_decide
end FifthStrict.CloudMiddle.Native3P0284B001
