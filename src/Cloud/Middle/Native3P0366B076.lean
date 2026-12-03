import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B076
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 5, 4, 6, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(17678029156913308,19037877553598947),(10763603109415485,11839963420357033),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-1359848396685640,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 5, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,11420,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01RLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R01 : hybridView.lookup (366,11458,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02LRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(21222713256085320,24759832132099540),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 5, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done))) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,11458,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,11533,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,18864634005409174),(141484755040568805,155633230544625685),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,11533,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 5, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,18864634005409174),(155633230544625685,169781706048682566),(24759832132099540,28296951008113761),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨45044056964189184,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19419340184987904,[0, 9, 2, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3062784850418688,[4, 12, 0, 2, 1, 3, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4531412038332160,[4, 12, 0, 9, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,11533,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 5, 4]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,11616,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 5, 4]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,11616,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(12916323731298582,15069044353181679),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 11, 6, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,11616,2,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B076
