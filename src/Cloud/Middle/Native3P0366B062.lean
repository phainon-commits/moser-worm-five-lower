import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 12]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 5, 6, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9761,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LLL : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01LLR : native3View.lookup (366,9761,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9761,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (366,9761,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 5, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9761,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (366,9761,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 5, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 5, 6, 4, 12]⟩,(.cut 4 7 true (.side 5 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,17678029156913308),(3229080932824645,4305441243766194),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9761,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (366,9804,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9804,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9804,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (366,9804,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9804,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (366,9804,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9804,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9804,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (366,9804,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9804,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(21222713256085320,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 0, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9804,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done)))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (366,9808,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9808,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (366,9808,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9808,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9808,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9808,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (366,9808,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LRL : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (366,9815,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9815,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(146790433354590135,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9815,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨29448894400617472,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨42608699637310464,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RLL : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12RLL : native3View.lookup (366,9827,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9827,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (366,9827,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9827,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (366,9827,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨29448894400617472,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨42608699637310464,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9827,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR14L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR14LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR14LRL : native3View.lookup (366,9830,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9830,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR14LRR : native3View.lookup (366,9830,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9830,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9830,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR15L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR15LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR15LRL : native3View.lookup (366,9830,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9830,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR15LRR : native3View.lookup (366,9830,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9830,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR15RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done)))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9830,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B062
